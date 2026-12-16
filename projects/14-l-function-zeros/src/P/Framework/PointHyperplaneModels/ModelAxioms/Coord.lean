module

public import P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Top
variable {p : ℕ} [Fact p.Prime]

abbrev submoduleAddSubmonoid (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (FpSpace p)
abbrev aevalNeIdeal (d : FpSpace p) : submoduleAddSubmonoid p := span (ZMod p) {d}
abbrev coordImpl (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : submoduleAddSubmonoid p :=
  Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : submoduleAddSubmonoid p := coordImpl p (Finset.range n)

theorem coordIff_6 {s : Finset ℕ} {v : FpSpace p} : v ∈ coordImpl p s ↔ ∀ i ∉ s, v i = 0 :=
  Finsupp.mem_supported' _ _
theorem iffCoordIffFiniteDimensional {n : ℕ} {v : FpSpace p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [coordIff_6]
theorem finiteDimensionalZModEq (i : ℕ) (v : FpSpace p) : coordFunctional p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (coordImpl p s) := by
  rw [coordImpl, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem coordEqBot : coordImpl p ∅ = ⊥ := by rw [coordImpl, Finset.coe_empty, Finsupp.supported_empty]
theorem coordIdentity_6 (i : ℕ) (s : Finset ℕ) :
    coordImpl p (insert i s) = aevalNeIdeal (e p i) ⊔ coordImpl p s := by
  rw [coordImpl, coordImpl, Finset.coe_insert, Set.insert_eq, Finsupp.supported_union]
  congr 1
  rw [Finsupp.supported_eq_span_single, Set.image_singleton]
  rfl
theorem coordIff_2 {i : ℕ} {s : Finset ℕ} : e p i ∈ coordImpl p s ↔ i ∈ s := by
  simp [coordIff_6, e, Finsupp.single_apply]; grind
theorem coordIdentity_7 (s : Finset ℕ) (i : ℕ) :
    coordImpl p s ⊓ LinearMap.ker (coordFunctional p i) = coordImpl p (s.erase i) := by
  ext v; simp [coordIff_6, finiteDimensionalZModEq]; grind
theorem vMembership_12 (v : FpSpace p) : ∀ᶠ n in atTop, v ∈ A p n :=
  ((eventually_all_finset v.support).2 fun i _ => eventually_gt_atTop i).mono fun _ hn =>
    iffCoordIffFiniteDimensional.2 fun i hi => by_contra fun h => (hn i (Finsupp.mem_support_iff.2 h)).not_ge hi
theorem bBound_21 (B : submoduleAddSubmonoid p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional (ZMod p) B›
  filter_upwards [(eventually_all_finset S).2 fun v _ => vMembership_12 v] with n hn
  exact hS ▸ span_le.2 fun v hvImpl => hn v hvImpl

theorem finrankIdentity_9 {B : submoduleAddSubmonoid p} [FiniteDimensional (ZMod p) B] {d : FpSpace p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(aevalNeIdeal d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have h0 : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
  have := Submodule.finrank_sup_add_finrank_inf_eq (aevalNeIdeal d) B
  rw [disjoint_iff.1 ((disjoint_span_singleton' h0).2 hd).symm, finrank_bot,
    finrank_span_singleton h0] at this
  norm_cast; omega
theorem linearMapEqB {B : submoduleAddSubmonoid p} {d : FpSpace p} {φ : FpDual p} (hd : d ∈ B) (h : φ d ≠ 0) :
    aevalNeIdeal d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v hvImpl => ?_
  have hw : v - (φ v / φ d) • d ∈ B ⊓ LinearMap.ker φ :=
    mem_inf.2 ⟨B.sub_mem hvImpl (B.smul_mem _ hd), by simp [div_mul_cancel₀ _ h]⟩
  simpa using add_mem (mem_sup_left (smul_mem _ (φ v / φ d) (mem_span_singleton_self d)))
    (mem_sup_right hw)
theorem finrankIdentity_14 {B : submoduleAddSubmonoid p} [FiniteDimensional (ZMod p) B] {d : FpSpace p} {φ : FpDual p}
    (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  have := finrankIdentity_9 (B := B ⊓ LinearMap.ker φ) (d := d) fun h' => h (mem_inf.1 h').2
  rwa [linearMapEqB hd h] at this
theorem uNotMem {C : submoduleAddSubmonoid p} {u v : FpSpace p} (hu : u ∉ C) (hvImpl : v ∉ aevalNeIdeal u ⊔ C) :
    u ∉ aevalNeIdeal v ⊔ C := fun h => hvImpl <| by
  have key (w : FpSpace p) : aevalNeIdeal w ⊔ C = span (ZMod p) (insert w (C : Set (FpSpace p))) := by
    rw [span_insert, span_eq]
  rw [key] at h ⊢
  exact mem_span_insert_exchange h (by rwa [span_eq])
theorem submoduleFgIffFiniteDimensional {P : submoduleAddSubmonoid p → Prop} {C B : submoduleAddSubmonoid p} [FiniteDimensional (ZMod p) B] (le : C ≤ B)
    (base : P C) (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (aevalNeIdeal d ⊔ D)) : P B := by
  suffices H : ∀ n D, D ≤ B → P D → finrank (ZMod p) B - finrank (ZMod p) D = n → P B from
    H _ C le base rfl
  intro n
  induction n with
  | zero => exact fun D hD hP hn => eq_of_le_of_finrank_le hD (by omega) ▸ hP
  | succ n ih =>
    intro D hD hP hn
    have := finiteDimensional_of_le hD
    obtain ⟨d, hdB, hDBound⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hD fun h => by subst h; omega)
    have hle := sup_le ((span_singleton_le_iff_mem _ _).2 hdB) hD
    have h2 := finrankIdentity_9 hDBound
    norm_cast at h2
    have h3 : finrank (ZMod p) ↥(aevalNeIdeal d ⊔ D) ≤ finrank (ZMod p) B := finrank_mono hle
    exact ih _ hle (step D d hD hdB hDBound hP) (by rw [h2] at h3 ⊢; omega)

theorem isHomogeneousIffClosure {B : submoduleAddSubmonoid p} [FiniteDimensional (ZMod p) B] {d : FpSpace p} (hd : d ∉ B) :
    ∃ φ : FpDual p, IsNonzeroFinitelySupported p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  let b := Module.finBasis (ZMod p) B
  have hspanImpl : span (ZMod p) (Set.range fun i => (b i : FpSpace p)) = B := by
    have := congrArg (Submodule.map B.subtype) b.span_eq
    rwa [map_span, ← Set.range_comp, Submodule.map_top, range_subtype] at this
  have hw : LinearIndependent (ZMod p) (Fin.cons d fun i => (b i : FpSpace p) :
      Fin (finrank (ZMod p) B + 1) → FpSpace p) :=
    linearIndependent_finCons.2 ⟨b.linearIndependent.map' B.subtype B.ker_subtype, by rwa [hspanImpl]⟩
  obtain ⟨φ, hφ, h⟩ := ringHomEqLamSubmodule _ hw
  have hB : span (ZMod p) (Set.range fun i => (b i : FpSpace p)) ≤ LinearMap.ker (φ 0) :=
    span_le.2 <| by rintro _ ⟨i, rfl⟩; simpa [(Fin.succ_ne_zero i).symm] using h 0 i.succ
  exact ⟨φ 0, hφ 0, by simpa using h 0 0, fun v hvImpl => hB (by rwa [hspanImpl])⟩
theorem atTopIdentity {B : submoduleAddSubmonoid p} [FiniteDimensional (ZMod p) B] {d : FpSpace p} (hd : d ∉ B) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = d ∧
      ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (subgroupZMod_5 p 0 n).1 v = v := by
  obtain ⟨φ, hφ, hHasDerivAtEqDifferentiableAt, hBBound_14⟩ := isHomogeneousIffClosure hd
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![d] ![φ] (by simpa using hφ) (by simpa using hHasDerivAtEqDifferentiableAt)
  simp at hg
  refine ⟨g, hg.1, ?_⟩
  filter_upwards [bBound_21 (B.map (g⁻¹).1.toLinearMap)] with n hn v hvImpl
  have hv0Impl : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hvImpl
    exact (hg.2 ▸ hBBound_14 w hw : toLinearMapOnePoint g (coordFunctional p 0) w = 0)
  have submoduleZMod_125 : v n = 0 := iffCoordIffFiniteDimensional.1 (hn hvImpl) n le_rfl
  ext j; simp [subgroupZMod_5, subgroupZMod_18, Equiv.swap_apply_def]; grind
theorem algebraMapEqMatrixDependent {u v : FpSpace p} (hvImpl : v ≠ 0) (hu : u ∉ aevalNeIdeal v) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  obtain ⟨φ, hφ, hSpanGtWithLp⟩ := ringHomEqLamSubmodule ![u, v] <| linearIndependent_fin2.2 ⟨by simpa using hvImpl,
    fun a h => hu (by simp at h; exact h ▸ smul_mem _ a (mem_span_singleton_self v))⟩
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity _ φ hφ hSpanGtWithLp
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1⟩

def adjoinLeSubmodule (B : submoduleAddSubmonoid p) : Subgroup (eventuallyFixingGL p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
private theorem comapBound_12 (g : eventuallyFixingGL p) :
    ∀ᶠ n in atTop, A p n ≤ (A p n).comap g.1.toLinearMap := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, g.1 (e p n) = e p n from g.2)
  filter_upwards [bBound_21 ((A p N).map g.1.toLinearMap)] with n hn
  conv_lhs => rw [A, coordImpl, Finsupp.supported_eq_span_single]
  refine span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  show g.1 (e p i) ∈ A p n
  rcases lt_or_ge i N with hiN | hiN
  · exact hn (mem_map_of_mem (coordIff_2.2 (Finset.mem_range.2 hiN)))
  · rw [hN i hiN]; exact coordIff_2.2 hi
theorem gMembership_12 (g : eventuallyFixingGL p) : ∀ᶠ n in atTop, g ∈ adjoinLeSubmodule (A p n) := by
  filter_upwards [comapBound_12 g, comapBound_12 g⁻¹] with n h₁ h₂
  exact fun v => ⟨fun hvImpl => g.1.symm_apply_apply v ▸ h₂ hvImpl, fun hvImpl => h₁ hvImpl⟩
theorem toLinearMapEqB {B : submoduleAddSubmonoid p} {g : eventuallyFixingGL p} (hg : g ∈ adjoinLeSubmodule B) : B.map g.1.toLinearMap = B :=
  le_antisymm (map_le_iff_le_comap.2 fun v => (hg v).2) fun v hvImpl =>
    mem_map.2 ⟨g.1.symm v, (hg _).1 (by simpa using hvImpl), by simp⟩
theorem linearMapIdentity_2 {B : submoduleAddSubmonoid p} {g : eventuallyFixingGL p} (hg : g ∈ adjoinLeSubmodule B) (φ : FpDual p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (toLinearMapOnePoint g φ) := by
  rw [map_inf _ g.1.injective, toLinearMapEqB hg, map_equiv_eq_comap_symm, toLinearMapOnePoint, LinearMap.ker_comp]

end ArithmeticProofFramework.ResidueGeometry.Top
