module

public import P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace

@[expose] public section

open Filter
namespace ArithmeticProofFramework.ResidueGeometry.PairSmulSmulIffPairAddSmulAddSmulTheory
section Plane
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V}
  {B : V → V → X} (symm : ∀ u v, B u v = B v u)
  (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (mvPolynomialDvdAeval : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale mvPolynomialDvdAeval
theorem addIdentity_430 {u v : V} (hu : u ∈ P) (hvImpl : v ∈ P) (h : LinearIndependent k ![u, v])
    {a : k} (ha : a ≠ 0) (b : k) : B (a • u + b • v) v = B u v := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero, scale a u v ha]
  calc B (a • u + b • v) v = B (a • u + b • v) (b • v) := by
        rw [symm _ (b • v), scale b v _ hb, symm]
    _ = B (a • u) (b • v) := mvPolynomialDvdAeval _ (P.smul_mem a hu) _ (P.smul_mem b hvImpl)
        ((LinearIndependent.pair_smul_smul_iff ha.isUnit (Ne.isUnit hb)).2 h)
    _ = B u v := by rw [scale a u _ ha, symm u (b • v), scale b v u hb, symm]
theorem addIdentity_432 {u v : V} (hu : u ∈ P) (hvImpl : v ∈ P) (h : LinearIndependent k ![u, v])
    {a b c d : k} (ha : a ≠ 0) (det : a * d ≠ b * c) :
    B (a • u + b • v) (c • u + d • v) = B u v := by
  have hvx : LinearIndependent k ![v, a • u + b • v] := by
    simpa using (LinearIndependent.pair_add_smul_add_smul_iff (0 : k) 1 a b).2
      ⟨h, by simpa using ha.symm⟩
  have e : a • (c • u + d • v) = (a * d - b * c) • v + c • (a • u + b • v) := by module
  calc B (a • u + b • v) (c • u + d • v)
      = B ((a * d - b * c) • v + c • (a • u + b • v)) (a • u + b • v) := by
        rw [← e, scale a _ _ ha, symm]
    _ = B (a • u + b • v) v := by
        rw [addIdentity_430 symm scale mvPolynomialDvdAeval hvImpl (P.add_mem (P.smul_mem a hu) (P.smul_mem b hvImpl)) hvx
          (sub_ne_zero.mpr det) c, symm]
    _ = B u v := addIdentity_430 symm scale mvPolynomialDvdAeval hu hvImpl h ha b
theorem spanIdentity_32 {u v u' v' : V} (hu : u ∈ P) (hvImpl : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  have m : ∀ {x y z w : V}, Submodule.span k {x, y} = Submodule.span k {z, w} →
      ∃ a b c d : k, a • x + b • y = z ∧ c • x + d • y = w := fun {x y z w} hs => by
    have m := fun {q} (hq : q ∈ ({z, w} : Set V)) => Submodule.mem_span_pair.1
      (hs.ge (Submodule.subset_span hq) : q ∈ Submodule.span k {x, y})
    obtain ⟨⟨a, b, h₁⟩, c, d, h₂⟩ := And.intro (m (q := z) (by simp)) (m (q := w) (by simp))
    exact ⟨a, b, c, d, h₁, h₂⟩
  obtain ⟨a, b, c, d, rfl, rfl⟩ := m hs
  obtain ⟨α, β, γ, δ, hα, hγ⟩ := m hs.symm
  have det := ((LinearIndependent.pair_add_smul_add_smul_iff a b c d).1
    ((LinearIndependent.pair_add_smul_add_smul_iff α β γ δ).1 (by rwa [hα, hγ])).1).2
  by_cases ha : a = 0
  · have hbc : b * c ≠ 0 := by simpa [ha] using det.symm
    rw [ha, zero_smul, zero_add, scale b v _ (left_ne_zero_of_mul hbc), symm v,
      addIdentity_430 symm scale mvPolynomialDvdAeval hu hvImpl h (right_ne_zero_of_mul hbc) d]
  · exact (addIdentity_432 symm scale mvPolynomialDvdAeval hu hvImpl h ha det).symm
end Plane
variable {p : ℕ} [Fact p.Prime] {u v : FpSpace p} {φ ψ : FpDual p}
structure frameInProof (u v : FpSpace p) (φ ψ : FpDual p) : Prop where
  hIntegrableOnGtRel_2 : IsNonzeroFinitelySupported p φ
  hIntegrableOnGtRel : IsNonzeroFinitelySupported p ψ
  hValueNeZero_3 : φ u ≠ 0
  hValueNeZero_6 : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0
theorem frameInProof.symm (h : frameInProof u v φ ψ) : frameInProof v u ψ φ :=
  ⟨h.hIntegrableOnGtRel, h.hIntegrableOnGtRel_2, h.hValueNeZero_6, h.hValueNeZero_3, h.eq₂, h.eq₁⟩
theorem frameInProof_53 {i j : ℕ} (h : i ≠ j) : frameInProof (e p i) (e p j) (coordFunctional p i) (coordFunctional p j) :=
  ⟨eventuallyGtAtTopMono i, eventuallyGtAtTopMono j, by simp, by simp, by simp [h], by simp [Ne.symm h]⟩
theorem frameInProof_56 {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    frameInProof (pointVector s) (pointVector t) (pointCovector t) (pointCovector s) :=
  ⟨linearMapZeroApply t, linearMapZeroApply s, fun h' => h (iffSubgroupZModAtTop.mp h').symm,
    fun h' => h (iffSubgroupZModAtTop.mp h'), iffSubgroupZModAtTop.mpr rfl, iffSubgroupZModAtTop.mpr rfl⟩
theorem submoduleIdentity_98 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]
theorem submoduleIdentity_67 (c : ZMod p) : Submodule.span (ZMod p) {e p 0, e p 1} =
    Submodule.span (ZMod p) {pointVector c, pointVector OnePoint.infty} :=
  submoduleIdentity_98 (e p 0) (e p 1) c
theorem submoduleIdentity_60 (c : ZMod p) : Submodule.span (ZMod p) {coordFunctional p 0, coordFunctional p 1} =
    Submodule.span (ZMod p) {pointCovector OnePoint.infty, pointCovector c} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 0, by simp [pointCovector]⟩, ⟨c, -1, by simp [pointCovector]⟩, ⟨1, 0, by simp [pointCovector]⟩,
    ⟨c, -1, by simp [pointCovector, sub_eq_add_neg]⟩]
theorem frameInProof.existsDerivationIdentityForallFinTwo (h : frameInProof u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : eventuallyFixingGL p,
    g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ toLinearMapOnePoint g (coordFunctional p 0) = φ ∧ toLinearMapOnePoint g (coordFunctional p 1) = ψ := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity (n := 2) ![u, v] ![φ, ψ]
    (fun i => by fin_cases i; exacts [h.hIntegrableOnGtRel_2, h.hIntegrableOnGtRel])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h.eq₁, h.eq₂])
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1, hg.1.2, hg.2.2⟩
theorem frameIdentity_3 (h : LinearIndependent (ZMod p) ![u, v]) :
    ∃ φ ψ, frameInProof u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, hfin, hφ⟩ := ringHomEqLamSubmodule (n := 2) ![u, v] h
  simp [Fin.forall_fin_two] at hφ
  exact ⟨φ 0, φ 1, ⟨hfin 0, hfin 1, by simp [hφ], by simp [hφ], hφ.1.2, hφ.2.1⟩, hφ.1.1, hφ.2.2⟩
theorem frameIdentity (hφ : IsNonzeroFinitelySupported p φ) (hψ : IsNonzeroFinitelySupported p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : ∃ u v, frameInProof u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨w, hw⟩ := existsSubgroupZModOnePoint (n := 2) ![φ, ψ] h
  simp [Fin.forall_fin_two] at hw
  exact ⟨w 0, w 1, ⟨hφ, hψ, by simp [hw], by simp [hw], hw.1.2, hw.2.1⟩, hw.1.1, hw.2.2⟩
theorem linearIndependentInProof_19 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  obtain rfl : s = 0 := by simpa [h, hx] using congrArg l hst
  simpa [hy] using hst
theorem frameInProof.pEqZero (h : frameInProof u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  linearIndependentInProof_19 φ h.hValueNeZero_3 (fun hvImpl => h.hValueNeZero_6 (by rw [hvImpl, map_zero])) h.eq₁
theorem frameInProof.indep' (h : frameInProof u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  linearIndependentInProof_19 (Module.Dual.eval (ZMod p) (FpSpace p) u) h.hValueNeZero_3 h.hIntegrableOnGtRel.1 h.eq₂
theorem existsFrame_3 (hφ : IsNonzeroFinitelySupported p φ) (hu : φ u ≠ 0) (hvImpl : v ≠ 0) (h : φ v = 0) :
    ∃ ψ, frameInProof u v φ ψ := by
  obtain ⟨_, ψ, hfr, _, _⟩ := frameIdentity_3 (linearIndependentInProof_19 φ hu hvImpl h)
  exact ⟨ψ, hφ, hfr.hIntegrableOnGtRel, hu, hfr.hValueNeZero_6, h, hfr.eq₂⟩
theorem existsFrame_5 (hφ : IsNonzeroFinitelySupported p φ) (hu : φ u ≠ 0) (hψ : IsNonzeroFinitelySupported p ψ) (h : ψ u = 0) :
    ∃ v, frameInProof u v φ ψ := by
  obtain ⟨_, v, hfr, _, _⟩ :=
    frameIdentity hφ hψ (linearIndependentInProof_19 (Module.Dual.eval (ZMod p) (FpSpace p) u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, hfr.hValueNeZero_6, hfr.eq₁, h⟩
theorem existsFrame_4 (hφ : IsNonzeroFinitelySupported p φ) (hu : φ u ≠ 0) : ∃ v ψ, frameInProof u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, existsFrame_3 hφ hu (valueNeZero_3 n) hn⟩
theorem valueNeZero_163 (hφ : IsNonzeroFinitelySupported p φ) : ∃ u, φ u ≠ 0 := by
  by_contra! hc
  exact hφ.1 (LinearMap.ext hc)
theorem existsFrame_7 (hu : u ≠ 0) : ∃ v φ ψ, frameInProof u v φ ψ := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := existsFrame_4 (eventuallyGtAtTopMono n) (u := u) hn
  exact ⟨v, _, ψ, h⟩
theorem existsFrame_8 (hφ : IsNonzeroFinitelySupported p φ) : ∃ u v ψ, frameInProof u v φ ψ := by
  obtain ⟨u, hu⟩ := valueNeZero_163 hφ
  exact ⟨u, existsFrame_4 hφ hu⟩
theorem existsFrame_6 (hφ : IsNonzeroFinitelySupported p φ) (hvImpl : v ≠ 0) (h : φ v = 0) : ∃ u ψ, frameInProof u v φ ψ := by
  obtain ⟨u, hu⟩ := valueNeZero_163 hφ
  exact ⟨u, existsFrame_3 hφ hu hvImpl h⟩
def submoduleZMod_84 (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (FpDual p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]
theorem atTopIdentity {χ : FpDual p} (hχ : χ = 0 ∨ IsNonzeroFinitelySupported p χ) (hψ : IsNonzeroFinitelySupported p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', IsNonzeroFinitelySupported p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  obtain ⟨M, hM⟩ := v.support.bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hχ.elim (fun h => .of_forall fun n => by simp [h]) (·.2)).and (hψ.2.and
      ((eventually_gt_atTop M).mono fun n hn =>
      Finsupp.notMem_support_iff.1 fun h => (hM h).not_gt hn)))
  refine ⟨N, fun n hn => ⟨(hN n hn).1, ψ + coordFunctional p n, ?_⟩⟩
  have h₁ : (ψ + coordFunctional p n) v ≠ 0 := by simpa [coordFunctional, (hN n hn).2.2]
  refine ⟨⟨fun h₀ => h₁ (by rw [h₀, LinearMap.zero_apply]), ?_⟩, h₁, by simp [(hN n hn).2.1]⟩
  filter_upwards [hψ.2, eventually_gt_atTop n] with m hm hmn
  simp [hm, hmn.ne]
end ArithmeticProofFramework.ResidueGeometry.PairSmulSmulIffPairAddSmulAddSmulTheory
