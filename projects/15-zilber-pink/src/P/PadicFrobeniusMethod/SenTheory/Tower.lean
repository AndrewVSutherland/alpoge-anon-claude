import P.PadicFrobeniusMethod.SenTheory.CyclotomicPrime
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PureShimura.AffineHeightInlIdentityCondition.NormedFieldIsUltrametricDistTheory
open IntermediateField IsUltrametricDist Filter
noncomputable section
variable {C : Type} [NormedField C] (K : Subfield C) (p : ℕ) [hp : Fact p.Prime]

def subgroupInProof_4 : Subgroup (C ≃+* C) where
  carrier := {σ | (∀ a, ‖σ a‖ = ‖a‖) ∧ ∀ a ∈ K, σ a = a}
  mul_mem' {σ _} x y := ⟨fun a => (x.1 _).trans (y.1 a), fun a h => (congrArg σ (y.2 a h)).trans (x.2 a h)⟩
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  inv_mem' {σ} x := ⟨fun a => (x.1 _).symm.trans (congrArg norm (σ.apply_symm_apply a)), fun a h => σ.symm_apply_eq.2 (x.2 a h).symm⟩
def subMemSubmodule : subgroupInProof_4 K →* ℤ_[p]ˣ := (cyclotomicCharacter C p).comp (subgroupInProof_4 K).subtype
def submoduleInProof_28 : Set (Subgroup (subgroupInProof_4 K)) := {N | ∃ b : Finset C, (∀ a ∈ b, IsAlgebraic K a) ∧ (∀ g : subgroupInProof_4 K, ∀ a ∈ b, g.1 a ∈ b) ∧
  ∀ g, g ∈ N ↔ ∀ a ∈ b, g.1 a = a}
variable {K p}
def subgroupInProof_4.vanishingIdealIff (g : subgroupInProof_4 K) : C ≃ₐ[K] C := AlgEquiv.ofRingEquiv (f := g.1) fun x => g.2.2 x x.2
theorem aevalIdentity_164 (b : Finset C) (h : ∀ a ∈ b, IsAlgebraic K a) : ∃ N ∈ submoduleInProof_28 K, ∀ g ∈ N, ∀ a ∈ b, g.1 a = a := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Finset C, ∀ x, x ∈ c ↔ ∃ a ∈ b, Polynomial.aeval x (minpoly K a) = 0 :=
    ⟨b.biUnion fun a => ((minpoly K a).aroots C).toFinset, fun x => Finset.mem_biUnion.trans (exists_congr fun a =>
      and_congr_right fun ha => Multiset.mem_toFinset.trans (Polynomial.mem_aroots.trans
        (and_iff_right (minpoly.ne_zero (h a ha).isIntegral))))⟩
  refine ⟨⟨⟨⟨{g | ∀ a ∈ c, g.1 a = a}, fun {σ _} x y a h => (congrArg σ.1 (y a h)).trans (x a h)⟩, fun _ _ => rfl⟩,
    fun {σ} x a h => σ.1.symm_apply_eq.2 (x a h).symm⟩, ⟨c, fun x hx => ?_, fun g x hx => ?_, fun _ => Iff.rfl⟩,
    fun g hg a ha => hg a ((hc a).2 ⟨a, ha, minpoly.aeval K a⟩)⟩
  · obtain ⟨a, ha, e⟩ := (hc x).1 hx
    exact ⟨_, minpoly.ne_zero (h a ha).isIntegral, e⟩
  · exact (hc _).2 (((hc x).1 hx).imp fun a e => ⟨e.1, (Polynomial.aeval_algHom_apply (subgroupInProof_4.vanishingIdealIff g) x _).trans
      (by rw [e.2, map_zero])⟩)
theorem normalBound {N : Subgroup (subgroupInProof_4 K)} (h : N ∈ submoduleInProof_28 K) : N.Normal ∧ N.FiniteIndex ∧ ∀ N' ∈ submoduleInProof_28 K, ∃ N'' ∈ submoduleInProof_28 K, N'' ≤ N ⊓ N' := by
  classical
  obtain ⟨b, b1Impl, b2Impl, b3Impl⟩ := h
  refine ⟨⟨fun n hn g => (b3Impl _).2 fun a ha => (congrArg g.1 ((b3Impl n).1 hn _ (b2Impl g⁻¹ a ha))).trans (g.1.apply_symm_apply a)⟩, ?_,
    fun N' ⟨c, c1, _, c3Impl⟩ => (aevalIdentity_164 (b ∪ c) fun a ha => (Finset.mem_union.1 ha).elim (b1Impl a) (c1 a)).imp fun M h => ⟨h.1,
      fun g hg => ⟨(b3Impl g).2 fun a ha => h.2 g hg a (Finset.mem_union_left _ ha),
        (c3Impl g).2 fun a ha => h.2 g hg a (Finset.mem_union_right _ ha)⟩⟩⟩
  haveI : Finite (subgroupInProof_4 K ⧸ N) := .of_injective (fun c (a : b) => (⟨_, b2Impl c.out a a.2⟩ : b)) fun c c' e =>
    (QuotientGroup.out_eq' c).symm.trans ((QuotientGroup.eq.2 ((b3Impl _).2 fun a ha => c.out.1.symm_apply_eq.2
      (congrArg Subtype.val (congrFun e ⟨a, ha⟩)).symm)).trans (QuotientGroup.out_eq' c'))
  exact Subgroup.finiteIndex_of_finite_quotient
theorem uIdentity_21 {G : Type} [Group G] (χ : G →* ℤ_[p]ˣ) (surjectiveMulVec : Function.Surjective χ) (N : Subgroup G) [N.Normal] [N.FiniteIndex] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℤ_[p]ˣ, ‖u.1 - 1‖ ≤ ε → ∃ g ∈ N, χ g = u := by
  have m0 : N.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have : 0 < ‖(N.index : ℤ_[p])‖ ^ 2 := pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 m0)) 2
  refine ⟨_, half_pos this, fun u hu => ?_⟩
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := (Polynomial.X ^ N.index - Polynomial.C u.1 : Polynomial ℤ_[p])) (a := (1 : ℤ_[p])) (by
    simpa [norm_sub_rev, Polynomial.derivative_X_pow] using hu.trans_lt (half_lt_self this))
  replace hz : z ^ N.index = u := by simpa [sub_eq_zero] using hz
  obtain ⟨g, hg⟩ := surjectiveMulVec ((isUnit_pow_iff m0).1 (hz ▸ u.isUnit)).unit
  exact ⟨_, N.pow_index_mem g, Units.ext (by rw [map_pow, hg]; exact hz)⟩

variable [IsAlgClosed C] [CharZero C]
theorem primeIff (g : subgroupInProof_4 K) (i : ℕ) (ζ : C) (e : ζ ^ p ^ i = 1) : g.1 ζ = ζ ^ (subMemSubmodule K p g).1.appr i :=
  (cyclotomicCharacter.spec p g.1 ζ e).trans (congrArg (ζ ^ ·) (ZMod.val_cast_of_lt (PadicInt.appr_lt _ i)))
theorem padicIntIdentity (g : subgroupInProof_4 K) (z : ℤ_[p]) {i : ℕ} {ζ : C} (h : IsPrimitiveRoot ζ (p ^ i)) (e : g.1 ζ = ζ ^ z.appr i) :
    PadicInt.toZModPow i (subMemSubmodule K p g).1 = PadicInt.toZModPow i z :=
  congrArg Nat.cast (h.pow_inj (PadicInt.appr_lt _ i) (PadicInt.appr_lt _ i) ((primeIff g i ζ h.pow_eq_one).symm.trans e))
theorem subIdentity_35 (g : subgroupInProof_4 K) (z : ℤ_[p]ˣ) (h : ∀ (i : ℕ) (ζ : C), ζ ^ p ^ i = 1 → g.1 ζ = ζ ^ z.1.appr i) : subMemSubmodule K p g = z :=
  Units.ext (PadicInt.ext_of_toZModPow.1 fun i => (HasEnoughRootsOfUnity.exists_primitiveRoot C (p ^ i)).elim fun ζ e =>
    padicIntIdentity g _ e (h i ζ e.pow_eq_one))
theorem apprIdentity (i : ℕ) (ζ : C) (e : ζ ^ p ^ i = 1) : ζ = ζ ^ (1 : ℤ_[p]).appr i := by
  have := primeIff (1 : subgroupInProof_4 (⊤ : Subfield C)) i ζ e
  rwa [map_one] at this
theorem iffKer (g : subgroupInProof_4 K) : g ∈ (subMemSubmodule K p).ker ↔ ∀ (ζ : C) i, ζ ^ p ^ i = 1 → g.1 ζ = ζ :=
  ⟨fun h ζ i e => by rw [primeIff g i ζ e, MonoidHom.mem_ker.1 h]; exact (apprIdentity i ζ e).symm,
    fun h => subIdentity_35 g 1 fun i ζ e => (h ζ i e).trans (apprIdentity i ζ e)⟩
omit [IsAlgClosed C] [CharZero C] in
theorem isAlgebraicInProof_27 {ζ : C} {i : ℕ} (e : ζ ^ p ^ i = 1) : IsAlgebraic K ζ := .of_pow (pow_pos hp.1.pos i) (e ▸ isAlgebraic_one)
theorem normBoundInProof_89 (ε : ℝ) (e0 : 0 < ε) : ∃ N ∈ submoduleInProof_28 K, ∀ g ∈ N, ‖(((subMemSubmodule K p g).1 : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ ε := by
  obtain ⟨i, hi⟩ := PadicInt.exists_pow_neg_lt p e0
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C (p ^ i)
  refine (aevalIdentity_164 {ζ} fun a ha => Finset.mem_singleton.1 ha ▸ isAlgebraicInProof_27 h.pow_eq_one).imp fun N n => ⟨n.1, fun g hg => ?_⟩
  refine le_trans ((PadicInt.norm_le_pow_iff_mem_span_pow ((subMemSubmodule K p g).1 - 1) i).2 ?_) hi.le
  rw [← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
  exact padicIntIdentity g 1 h ((n.2 g hg ζ (Finset.mem_singleton_self ζ)).trans (apprIdentity i ζ h.pow_eq_one))
variable (C p) in
theorem towerImpl : ∃ ζ : ℕ → C, ∀ j, IsPrimitiveRoot (ζ j) (p ^ j) ∧ ζ (j + 1) ^ p = ζ j := by
  have st : ∀ j (z : {z : C // IsPrimitiveRoot z (p ^ j)}), ∃ w : {z : C // IsPrimitiveRoot z (p ^ (j + 1))}, w.1 ^ p = z.1 :=
    fun j z => by
      obtain ⟨w, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C (p ^ (j + 1))
      have h1 := h.pow (pow_pos hp.1.pos _) (pow_succ' p j)
      obtain _ | j := j
      · exact ⟨⟨w, h⟩, (IsPrimitiveRoot.one_right_iff.1 h1).trans (IsPrimitiveRoot.one_right_iff.1 z.2).symm⟩
      obtain ⟨i, -, c, e⟩ := h1.isPrimitiveRoot_iff.1 z.2
      exact ⟨⟨w ^ i, h.pow_of_coprime i (((Nat.coprime_pow_right_iff j.succ_pos _ _).1 c).pow_right _)⟩,
        (pow_right_comm _ _ _).trans e⟩
  choose f hf using st
  let ζ : ∀ j, {z : C // IsPrimitiveRoot z (p ^ j)} := fun j => Nat.rec ⟨1, IsPrimitiveRoot.one⟩ f j
  exact ⟨fun j => (ζ j).1, fun j => ⟨(ζ j).2, hf j (ζ j)⟩⟩
theorem xMemSubfield (g1 : ∀ σ : C ≃+* C, (∀ a ∈ K, σ a = a) → ∃ τ : subgroupInProof_4 K, ∀ a, IsAlgebraic K a → τ.1 a = σ a) {ζ : ℕ → C}
    (hζ : ∀ j, IsPrimitiveRoot (ζ j) (p ^ j)) {x : C} (al : IsAlgebraic K x) (fx : ∀ g ∈ (subMemSubmodule K p).ker, g.1 x = x) :
    ∃ j, x ∈ Subfield.closure (insert (ζ j) K) := by
  haveI := algebraicClosure.isAlgClosure K C
  have un : ∀ a ∈ intermediateFieldInProof_32 K (algebraicClosure K C) p, ∀ᶠ j in atTop, (a : C) ∈ Subfield.closure (insert (ζ j) K) := fun a ha => by
    induction ha using adjoin_induction with
    | mem z h =>
      refine h.elim fun n e => (eventually_ge_atTop n).mono fun m l => ?_
      obtain ⟨i, -, e⟩ := (hζ m).eq_pow_of_pow_eq_one (ξ := (z : C)) (by
        rw [← Nat.add_sub_cancel' l, pow_add, pow_mul, show (z : C) ^ p ^ n = 1 from congrArg Subtype.val e, one_pow])
      exact e ▸ pow_mem (Subfield.subset_closure (.inl rfl)) i
    | algebraMap a => exact .of_forall fun m => Subfield.subset_closure (.inr a.2)
    | add a b _ _ x y => exact (x.and y).mono fun m h => add_mem h.1 h.2
    | inv a _ x => exact x.mono fun m h => inv_mem h
    | mul a b _ _ x y => exact (x.and y).mono fun m h => mul_mem h.1 h.2
  refine (un ⟨x, mem_algebraicClosure_iff.2 al⟩ ((InfiniteGalois.fixedField_fixingSubgroup _).le
    ((mem_fixedField_iff _ _).2 fun τ hτ => Subtype.ext ?_))).exists
  obtain ⟨σ, hσ⟩ := algebraMapIdentity_82 (Ω := C) τ.toRingEquiv
  obtain ⟨g, hg⟩ := g1 σ fun a ha => (hσ (algebraMap K _ ⟨a, ha⟩)).trans (congrArg Subtype.val (τ.commutes ⟨a, ha⟩))
  refine (hσ _).symm.trans ((hg x al).symm.trans (fx g ((iffKer g).2 fun ξ i e => (hg ξ (isAlgebraicInProof_27 e)).trans ?_)))
  exact (hσ ⟨ξ, mem_algebraicClosure_iff.2 (isAlgebraicInProof_27 e)⟩).trans (congrArg Subtype.val ((mem_fixingSubgroup_iff _ _).1 hτ _
    (subset_adjoin _ _ ⟨i, Subtype.ext e⟩)))
omit [IsAlgClosed C] [CharZero C] in
theorem xMemAddSubgroup_2 (W : Subring C) (ζ : C) {x : C} (h : x ∈ Subring.closure (insert ζ W : Set C)) :
    x ∈ AddSubgroup.closure {w | ∃ c ∈ W, ∃ i : ℕ, w = c * ζ ^ i} :=
  AddSubgroup.closure_mono (fun w hw => by
    induction hw using Submonoid.closure_induction with
    | mem z h => exact h.elim (fun e => ⟨1, one_mem W, 1, by simp [e]⟩) fun e => ⟨z, e, 0, by simp⟩
    | one => exact ⟨1, one_mem W, 0, by simp⟩
    | mul a b _ _ x y =>
      obtain ⟨c, c1, i, rfl⟩ := x
      obtain ⟨d, d1, j, rfl⟩ := y
      exact ⟨c * d, mul_mem c1 d1, i + j, by ring⟩) (Subring.mem_closure_iff.1 h)

end
end PureShimura.AffineHeightInlIdentityCondition.NormedFieldIsUltrametricDistTheory
